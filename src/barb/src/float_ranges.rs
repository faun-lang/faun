//! Infers the magnitudes that each float can have.
//!
//! In Barb a float is a natural that holds its bits, so each value gets two
//! magnitudes, one if read as a binary32 and one if read as a binary64. As with
//! integer ranges, a parameter can have the magnitude of any argument that a
//! call passes.
//!
//! Constants, the elements of constant lists and the results of recognized
//! operations have known magnitudes. A test of a float's exponent field narrows
//! the float in each arm. Lowering uses the results for `F64.product_error`: if
//! both factors are proven to be in range, it computes Dekker's product without
//! testing them ([floats](../../../docs/ranges.md#floats)).

mod magnitude;

use std::collections::{HashMap, VecDeque};

pub(crate) use magnitude::Magnitude;

use super::facts::{Operation, Recognised, SequenceOperation};
use super::model::{Arm, Body, ConstId, Expr, ExprId, FnId, Local, Range, TypeId};
use super::program::Program;
use super::{Bounds, ConstantView, TypeShape};
use crate::float::{Float, Format, Operation as FloatOp};

/// The inferred facts about floats: the result of each float operation, the
/// arguments of each definition, and the calls of `product_error` that Dekker's
/// product computes exactly.
#[derive(Clone, Debug, Default)]
pub struct FloatRanges {
    results: Vec<Option<(Format, Magnitude)>>,
    parameters: Vec<Vec<Option<(Format, Magnitude)>>>,
    splits: Vec<Option<ExactSplit>>,
}

/// A call of `product_error` whose factors are proven to be in the range where
/// Dekker's product is exact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactSplit {
    /// A local in scope that holds the rounded product.
    pub product: Option<Local>,
}

impl FloatRanges {
    /// Returns the split for the call `id` of `product_error`, if its factors
    /// are proven to be in range.
    #[must_use]
    pub fn exact_split(&self, id: ExprId) -> Option<ExactSplit> {
        self.splits.get(id.index()).copied().flatten()
    }

    /// Returns the format and the possible results of the float operation that
    /// `id` calls.
    pub(crate) fn result(&self, id: ExprId) -> Option<(Format, Magnitude)> {
        self.results.get(id.index()).copied().flatten()
    }

    /// Returns the format and the possible values of parameter `at` of `id`, if
    /// it is a float.
    pub(crate) fn parameter(&self, id: FnId, at: usize) -> Option<(Format, Magnitude)> {
        *self.parameters.get(id.index())?.get(at)?
    }
}

/// Infers the magnitudes of the floats in `program`. `bounds` gives the integer
/// range of each expression.
pub(crate) fn analyze(
    program: &Program,
    recognised: &Recognised,
    bounds: &dyn Fn(ExprId) -> Bounds,
) -> FloatRanges {
    if recognised.floats.iter().all(Option::is_none) {
        return FloatRanges::default();
    }
    let mut analysis = Analysis::new(program, recognised, bounds);
    analysis.settle();
    // An expression can be evaluated in more than one context, so its result
    // must cover all of them.
    let mut results: Vec<Option<(Format, Magnitude)>> = vec![None; program.exprs_count()];
    let mut splits: Vec<Option<Option<ExactSplit>>> = vec![None; program.exprs_count()];
    for id in program.function_ids() {
        let walked = analysis.walk(id);
        for (expr, format, magnitude) in walked.results {
            let result = &mut results[expr.index()];
            *result = Some((
                format,
                result.map_or(magnitude, |(_, earlier)| earlier.join(magnitude)),
            ));
        }
        for (expr, split) in walked.splits {
            let verdict = &mut splits[expr.index()];
            *verdict = Some(verdict.map_or(split, |earlier| {
                earlier.zip(split).map(|(a, b)| ExactSplit {
                    product: a.product.filter(|&product| b.product == Some(product)),
                })
            }));
        }
    }
    FloatRanges {
        results,
        parameters: parameters(program, recognised, &analysis.parameters),
        splits: splits.into_iter().map(Option::flatten).collect(),
    }
}

/// Returns the magnitude of each float parameter.
fn parameters(
    program: &Program,
    recognised: &Recognised,
    passed: &[Vec<Inferred>],
) -> Vec<Vec<Option<(Format, Magnitude)>>> {
    // A type is a float if a float operation returns it.
    let formats: HashMap<TypeId, Format> = program
        .function_ids()
        .filter_map(|id| {
            Some((
                program.function(id).result,
                recognised.floats[id.index()]?.format,
            ))
        })
        .collect();
    program
        .function_ids()
        .map(|id| {
            program
                .params(id)
                .iter()
                .zip(&passed[id.index()])
                .map(|(ty, param)| {
                    let &format = formats.get(ty)?;
                    Some((format, param.magnitudes.of(format)))
                })
                .collect()
        })
        .collect()
}

/// The magnitudes of one value, read in each format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Magnitudes {
    binary32: Magnitude,
    binary64: Magnitude,
}

impl Magnitudes {
    const NOTHING: Self = Self {
        binary32: Magnitude::NOTHING,
        binary64: Magnitude::NOTHING,
    };

    const ANY: Self = Self {
        binary32: Magnitude::any(Format::Binary32),
        binary64: Magnitude::any(Format::Binary64),
    };

    fn of_pattern(pattern: u64) -> Self {
        Self {
            binary32: if pattern <= Format::Binary32.greatest() {
                Magnitude::of_pattern(Format::Binary32, pattern)
            } else {
                Magnitude::any(Format::Binary32)
            },
            binary64: Magnitude::of_pattern(Format::Binary64, pattern),
        }
    }

    const fn of(self, format: Format) -> Magnitude {
        match format {
            Format::Binary32 => self.binary32,
            Format::Binary64 => self.binary64,
        }
    }

    /// Returns magnitudes that limit only `format`.
    const fn only(format: Format, magnitude: Magnitude) -> Self {
        match format {
            Format::Binary32 => Self {
                binary32: magnitude,
                ..Self::ANY
            },
            Format::Binary64 => Self {
                binary64: magnitude,
                ..Self::ANY
            },
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            binary32: self.binary32.join(other.binary32),
            binary64: self.binary64.join(other.binary64),
        }
    }
}

/// The number of times that a parameter or result may grow before it is taken
/// to be any float. Without a limit, a recursion that keeps increasing a float
/// would be analyzed again and again.
const GROWTH: u8 = 8;

#[derive(Clone, Debug)]
struct Inferred {
    magnitudes: Magnitudes,
    growth: u8,
}

impl Inferred {
    const fn new(magnitudes: Magnitudes) -> Self {
        Self {
            magnitudes,
            growth: 0,
        }
    }

    /// Joins `more` into the magnitudes and returns whether they grew.
    fn grow(&mut self, more: Magnitudes) -> bool {
        let joined = self.magnitudes.join(more);
        if joined == self.magnitudes {
            return false;
        }
        self.growth += 1;
        self.magnitudes = if self.growth > GROWTH {
            Magnitudes::ANY
        } else {
            joined
        };
        true
    }
}

struct Analysis<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    bounds: &'a dyn Fn(ExprId) -> Bounds,
    parameters: Vec<Vec<Inferred>>,
    results: Vec<Inferred>,
    callers: Vec<Vec<FnId>>,
    elements: std::cell::RefCell<HashMap<ConstId, Magnitudes>>,
}

impl<'a> Analysis<'a> {
    fn new(
        program: &'a Program,
        recognised: &'a Recognised,
        bounds: &'a dyn Fn(ExprId) -> Bounds,
    ) -> Self {
        let mut callers = vec![Vec::new(); program.functions().len()];
        for id in program.function_ids() {
            if let Some(body) = program.function(id).body() {
                for callee in callees(program, body) {
                    if !callers[callee.index()].contains(&id) {
                        callers[callee.index()].push(id);
                    }
                }
            }
        }
        // These definitions can get arguments that no call here passes. The
        // entry is called from outside, and lowering calls the bodies of
        // recognized definitions.
        let parameters = program
            .function_ids()
            .map(|id| {
                let unseen = callers[id.index()].is_empty() || recognised.is_recognised(id);
                let start = if unseen {
                    Magnitudes::ANY
                } else {
                    Magnitudes::NOTHING
                };
                vec![Inferred::new(start); program.params(id).len()]
            })
            .collect();
        Self {
            program,
            recognised,
            bounds,
            parameters,
            results: vec![Inferred::new(Magnitudes::NOTHING); program.functions().len()],
            callers,
            elements: std::cell::RefCell::default(),
        }
    }

    fn settle(&mut self) {
        let mut queue: VecDeque<FnId> = self.program.function_ids().collect();
        let mut queued = vec![true; self.program.functions().len()];
        while let Some(id) = queue.pop_front() {
            queued[id.index()] = false;
            let walked = self.walk(id);
            let mut grown = Vec::new();
            for (callee, arguments) in walked.calls {
                let parameters = &mut self.parameters[callee.index()];
                for (parameter, argument) in parameters.iter_mut().zip(arguments) {
                    if parameter.grow(argument) {
                        grown.push(callee);
                    }
                }
            }
            if let Some(result) = walked.result
                && self.results[id.index()].grow(result)
            {
                grown.extend(&self.callers[id.index()]);
            }
            for id in grown {
                if !std::mem::replace(&mut queued[id.index()], true) {
                    queue.push_back(id);
                }
            }
        }
    }

    fn walk(&self, id: FnId) -> Walked {
        let Some(body) = self.program.function(id).body() else {
            return Walked::default();
        };
        let mut walk = Walk {
            analysis: self,
            values: Vec::new(),
            magnitudes: Vec::new(),
            choices: Vec::new(),
            inlining: vec![id],
            walked: Walked::default(),
        };
        let scope = self.parameters[id.index()]
            .iter()
            .map(|parameter| walk.add(Value::Other, parameter.magnitudes))
            .collect();
        let result = walk.body(body, scope);
        walk.walked.result = Some(walk.magnitudes[result]);
        walk.walked
    }

    fn elements(&self, list: ConstId) -> Magnitudes {
        *self
            .elements
            .borrow_mut()
            .entry(list)
            .or_insert_with(|| constant_elements(self.program, list))
    }
}

fn callees(program: &Program, body: Body) -> Vec<FnId> {
    let mut found = Vec::new();
    let mut bodies = vec![body];
    while let Some(body) = bodies.pop() {
        for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
            match program.expr(expr) {
                Expr::Call(callee, _) => found.push(callee),
                Expr::Match(_, arms) => {
                    bodies.extend(program.arms(arms).iter().map(|arm| arm.body));
                }
                Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => {}
            }
        }
    }
    found
}

fn constant_elements(program: &Program, list: ConstId) -> Magnitudes {
    let ConstantView::Spine(spine) = program.constant(list).view() else {
        return Magnitudes::ANY;
    };
    spine
        .elements()
        .iter()
        .fold(Magnitudes::NOTHING, |magnitudes, element| {
            let pattern = element.first().and_then(|&value| {
                let value = super::single_field_constant(program, value);
                match value.view() {
                    ConstantView::Natural(natural) => natural.try_u64().ok(),
                    _ => None,
                }
            });
            magnitudes.join(pattern.map_or(Magnitudes::ANY, Magnitudes::of_pattern))
        })
}

#[derive(Clone, Copy, Debug)]
enum Value {
    Number(u128),
    Natural(Operation, usize, usize),
    /// The result of a match. This is an index into `Walk::choices`, which
    /// holds the results of the arms.
    Choice(usize),
    List(ConstId),
    /// The rest of a constant list after some elements were dropped.
    Dropped(ConstId),
    /// The rounded product of two values in a format.
    Product(Format, usize, usize),
    Other,
}

#[derive(Default)]
struct Walked {
    calls: Vec<(FnId, Vec<Magnitudes>)>,
    result: Option<Magnitudes>,
    results: Vec<(ExprId, Format, Magnitude)>,
    splits: Vec<(ExprId, Option<ExactSplit>)>,
}

struct Walk<'a, 'b> {
    analysis: &'b Analysis<'a>,
    values: Vec<Value>,
    magnitudes: Vec<Magnitudes>,
    choices: Vec<Vec<usize>>,
    /// The definitions being analyzed at a call of them, innermost last.
    inlining: Vec<FnId>,
    walked: Walked,
}

/// The largest size of a definition that is analyzed at each call, as
/// `Program::code_size` measures, and the greatest nesting of such calls.
const INLINED_SIZE: usize = 96;
const INLINED_DEPTH: usize = 4;

/// The range of exponent fields for which an arm is taken. `pattern` is the
/// float that was tested.
struct Narrowing {
    pattern: usize,
    format: Format,
    least: u16,
    most: u16,
}

impl<'a> Walk<'a, '_> {
    fn add(&mut self, value: Value, magnitudes: Magnitudes) -> usize {
        self.values.push(value);
        self.magnitudes.push(magnitudes);
        self.values.len() - 1
    }

    const fn program(&self) -> &'a Program {
        self.analysis.program
    }

    fn body(&mut self, body: Body, mut scope: Vec<usize>) -> usize {
        for &expr in self.program().bindings(body.bindings) {
            let value = self.expr(expr, &scope);
            scope.push(value);
        }
        self.expr(body.tail, &scope)
    }

    fn expr(&mut self, id: ExprId, scope: &[usize]) -> usize {
        match self.program().expr(id) {
            Expr::Atom(atom) => scope[atom.0.index()],
            Expr::Static(constant) => self.constant(constant),
            Expr::Con(ctor, args) => {
                let owner = self.program().ctor(ctor).owner;
                if matches!(
                    super::type_shape(self.program(), owner),
                    TypeShape::Wrapper { .. }
                ) {
                    scope[self.program().atoms(args)[0].0.index()]
                } else {
                    self.add(Value::Other, Magnitudes::ANY)
                }
            }
            Expr::Call(callee, args) => {
                let value = self.call(id, callee, args, scope);
                self.bounded(value, id)
            }
            Expr::Match(on, arms) => {
                let fresh = self.values.len();
                let value = self.choice(scope[on.0.index()], arms, scope);
                if value < fresh {
                    value
                } else {
                    self.bounded(value, id)
                }
            }
        }
    }

    /// Narrows `value`, the result of `id`, to the patterns within the integer
    /// range of `id`.
    fn bounded(&mut self, value: usize, id: ExprId) -> usize {
        let bounds = (self.analysis.bounds)(id);
        let (Some(most), least) = (bounds.high, bounds.low) else {
            return value;
        };
        let magnitudes = &mut self.magnitudes[value];
        magnitudes.binary32 =
            magnitudes
                .binary32
                .meet(Magnitude::of_patterns(Format::Binary32, least, most));
        magnitudes.binary64 =
            magnitudes
                .binary64
                .meet(Magnitude::of_patterns(Format::Binary64, least, most));
        value
    }

    fn constant(&mut self, constant: ConstId) -> usize {
        let value = super::single_field_constant(self.program(), self.program().constant(constant));
        match value.view() {
            ConstantView::Natural(natural) => match u128::try_from(natural.to_biguint()) {
                Ok(number) => {
                    let magnitudes =
                        u64::try_from(number).map_or(Magnitudes::ANY, Magnitudes::of_pattern);
                    self.add(Value::Number(number), magnitudes)
                }
                Err(_) => self.add(Value::Other, Magnitudes::ANY),
            },
            ConstantView::Spine(_) => self.add(Value::List(constant), Magnitudes::ANY),
            ConstantView::Constructor(_) => self.add(Value::Other, Magnitudes::ANY),
        }
    }

    fn call(&mut self, id: ExprId, callee: FnId, args: Range, scope: &[usize]) -> usize {
        let args: Vec<usize> = self
            .program()
            .atoms(args)
            .iter()
            .map(|atom| scope[atom.0.index()])
            .collect();
        let recognised = self.analysis.recognised;
        if let Some(float) = recognised.floats[callee.index()] {
            return self.float(id, float, &args, scope);
        }
        if let (Some(operation), &[a, b]) = (recognised.operations[callee.index()], &args[..]) {
            let value = self.add(Value::Natural(operation, a, b), Magnitudes::ANY);
            self.magnitudes[value] = self.preserved(value);
            return value;
        }
        if recognised.sequences[callee.index()] == Some(SequenceOperation::Drop)
            && let Value::List(list) | Value::Dropped(list) = self.values[args[0]]
        {
            return self.add(Value::Dropped(list), Magnitudes::ANY);
        }
        if recognised.is_recognised(callee) {
            return self.add(Value::Other, Magnitudes::ANY);
        }
        let arguments = args.iter().map(|&arg| self.magnitudes[arg]).collect();
        self.walked.calls.push((callee, arguments));
        if let Some(result) = self.inlined(callee, args) {
            return result;
        }
        let result = self.analysis.results[callee.index()].magnitudes;
        self.add(Value::Other, result)
    }

    fn float(&mut self, id: ExprId, float: Float, args: &[usize], scope: &[usize]) -> usize {
        let operands: Vec<_> = args
            .iter()
            .map(|&arg| self.magnitudes[arg].of(float.format))
            .collect();
        if float.operation == FloatOp::ProductError {
            let split = (float.format == Format::Binary64
                && operands[0].splits_exactly(operands[1]))
            .then(|| ExactSplit {
                product: self.product(float.format, args, scope),
            });
            self.walked.splits.push((id, split));
        }
        let result = magnitude::after(float.operation, float.format, &operands);
        self.walked.results.push((id, float.format, result));
        let value = match (float.operation, args) {
            (FloatOp::Mul, &[a, b]) => Value::Product(float.format, a, b),
            _ => Value::Other,
        };
        self.add(value, Magnitudes::only(float.format, result))
    }

    /// Returns a local in scope that holds the product of `factors`.
    fn product(&self, format: Format, factors: &[usize], scope: &[usize]) -> Option<Local> {
        let &[x, y] = factors else { return None };
        let at = scope.iter().position(|&value| {
            matches!(self.values[value], Value::Product(product, a, b)
                if product == format && ((a, b) == (x, y) || (a, b) == (y, x)))
        })?;
        Some(Local::at(at))
    }

    /// Analyzes the body of a small definition with the arguments of this call.
    ///
    /// A helper may read an exponent field for its caller. Analyzing it here
    /// lets a test of that field narrow the float that the caller passed.
    fn inlined(&mut self, callee: FnId, args: Vec<usize>) -> Option<usize> {
        let body = self.program().function(callee).body()?;
        if self.inlining.len() >= INLINED_DEPTH
            || self.inlining.contains(&callee)
            || self.program().code_size(body) > INLINED_SIZE
        {
            return None;
        }
        self.inlining.push(callee);
        let result = self.body(body, args);
        self.inlining.pop();
        Some(result)
    }

    fn number(&self, value: usize) -> Option<u128> {
        match self.values[value] {
            Value::Number(number) => Some(number),
            _ => None,
        }
    }

    /// Returns the value that has the same magnitude as `value` in `format`, if
    /// `value` keeps all its bits below the sign.
    ///
    /// It does if it is a mask that clears at most the sign, a remainder by a
    /// power of two above those bits, or a remainder by a number greater than
    /// the value.
    fn kept(&self, value: usize, format: Format) -> Option<usize> {
        let low = (1u128 << (format.bits() - 1)) - 1;
        let Value::Natural(operation, a, b) = self.values[value] else {
            return None;
        };
        match operation {
            Operation::And => [(a, b), (b, a)]
                .into_iter()
                .find(|&(_, mask)| self.number(mask).is_some_and(|mask| mask & low == low))
                .map(|(inner, _)| inner),
            Operation::Mod => {
                let modulus = self.number(b)?;
                let past = (modulus.is_power_of_two() && modulus > low)
                    || self.below(a).is_some_and(|most| most < modulus);
                past.then_some(a)
            }
            _ => None,
        }
    }

    fn preserved(&self, value: usize) -> Magnitudes {
        let kept = |format| {
            self.kept(value, format).map_or_else(
                || Magnitude::any(format),
                |inner| self.magnitudes[inner].of(format),
            )
        };
        Magnitudes {
            binary32: kept(Format::Binary32),
            binary64: kept(Format::Binary64),
        }
    }

    /// Returns the greatest possible number, if it is a constant or a mask
    /// limits it.
    fn below(&self, value: usize) -> Option<u128> {
        match self.values[value] {
            Value::Number(number) => Some(number),
            Value::Natural(Operation::And, a, b) => self.number(a).or_else(|| self.number(b)),
            Value::Natural(Operation::Mod, value, _) => self.below(value),
            _ => None,
        }
    }

    fn choice(&mut self, on: usize, arms: Range, scope: &[usize]) -> usize {
        let mut joined = Magnitudes::NOTHING;
        let mut results = Vec::new();
        for &arm in self.program().arms(arms) {
            let fields = self.fields(on, arm);
            let mut inner = scope.to_vec();
            inner.extend(fields);
            let before = self.narrow(self.narrowing(on, arm));
            let result = self.body(arm.body, inner);
            joined = joined.join(self.magnitudes[result]);
            results.push(result);
            for (value, magnitudes) in before.into_iter().rev() {
                self.magnitudes[value] = magnitudes;
            }
        }
        if let &[only] = results.as_slice() {
            return only;
        }
        self.choices.push(results);
        self.add(Value::Choice(self.choices.len() - 1), joined)
    }

    /// Narrows the values that a test limits. Returns their earlier magnitudes,
    /// so that the caller can restore them.
    fn narrow(&mut self, narrowing: Option<Narrowing>) -> Vec<(usize, Magnitudes)> {
        let Some(narrowing) = narrowing else {
            return Vec::new();
        };
        self.chain(&narrowing)
            .into_iter()
            .map(|value| {
                let before = self.magnitudes[value];
                let narrowed = before.of(narrowing.format).within(
                    narrowing.format,
                    narrowing.least,
                    narrowing.most,
                );
                self.magnitudes[value] = match narrowing.format {
                    Format::Binary32 => Magnitudes {
                        binary32: narrowed,
                        ..before
                    },
                    Format::Binary64 => Magnitudes {
                        binary64: narrowed,
                        ..before
                    },
                };
                (value, before)
            })
            .collect()
    }

    /// Returns the values that `arm` binds. The field of a wrapper is the
    /// wrapped value. An element taken from a constant list can be any of its
    /// elements.
    fn fields(&mut self, on: usize, arm: Arm) -> Vec<usize> {
        let program = self.analysis.program;
        let owner = program.ctor(arm.ctor).owner;
        let count = program.fields(arm.ctor).len();
        match super::type_shape(program, owner) {
            TypeShape::Wrapper { .. } => vec![on],
            TypeShape::Sequence {
                push, recursive, ..
            } if push == arm.ctor => {
                let list = match self.values[on] {
                    Value::List(list) | Value::Dropped(list) => Some(list),
                    _ => None,
                };
                let element = list.map_or(Magnitudes::ANY, |list| self.analysis.elements(list));
                let rest = list.map_or(Value::Other, Value::Dropped);
                (0..count)
                    .map(|at| {
                        if at == recursive {
                            self.add(rest, Magnitudes::ANY)
                        } else {
                            self.add(Value::Other, element)
                        }
                    })
                    .collect()
            }
            _ => (0..count)
                .map(|_| self.add(Value::Other, Magnitudes::ANY))
                .collect(),
        }
    }

    /// Returns the limits that `arm` puts on a float, if the match is on a
    /// comparison of its exponent field with a number.
    fn narrowing(&self, on: usize, arm: Arm) -> Option<Narrowing> {
        let Value::Natural(comparison, left, right) = self.values[on] else {
            return None;
        };
        let (Operation::LessThan { yes, no } | Operation::Equals { yes, no }) = comparison else {
            return None;
        };
        let holds = match arm.ctor {
            ctor if ctor == yes => true,
            ctor if ctor == no => false,
            _ => return None,
        };
        let (field, number, field_first) = match (self.number(left), self.number(right)) {
            (_, Some(number)) => (self.field(left)?, number, true),
            (Some(number), _) => (self.field(right)?, number, false),
            _ => return None,
        };
        let top = Magnitude::top(field.format);
        let number = u16::try_from(number.min(u128::from(top) + 1)).expect("clamped to a field");
        let (least, most) = match (comparison, holds, field_first) {
            (Operation::LessThan { .. }, true, true) => (0, number.checked_sub(1)?),
            (Operation::LessThan { .. }, false, true) => (number, top),
            (Operation::LessThan { .. }, true, false) => (number + 1, top),
            (Operation::LessThan { .. }, false, false) => (0, number),
            (_, true, _) => (number, number),
            (_, false, _) if number == 0 => (1, top),
            (_, false, _) if number == top => (0, top - 1),
            (_, false, _) => return None,
        };
        Some(Narrowing {
            pattern: field.pattern,
            format: field.format,
            least,
            most,
        })
    }

    /// Returns the float whose exponent field is `value`. The field is computed
    /// by dividing the pattern by the size of the fraction, with a mask that
    /// removes the sign or a pattern known to be below it.
    fn field(&self, value: usize) -> Option<Field> {
        let format_of = |divisor: usize| match self.number(divisor)? {
            0x10_0000_0000_0000 => Some(Format::Binary64),
            0x80_0000 => Some(Format::Binary32),
            _ => None,
        };
        match self.values[value] {
            Value::Natural(Operation::Mod, inner, modulus) if self.number(modulus)? > 0x7ff => {
                self.field(inner)
            }
            Value::Natural(Operation::And, a, b) => {
                let (shifted, mask) = if self.number(b).is_some() {
                    (a, b)
                } else {
                    (b, a)
                };
                let Value::Natural(Operation::Div, pattern, divisor) = self.values[shifted] else {
                    return None;
                };
                let format = format_of(divisor)?;
                (self.number(mask)? == u128::from(Magnitude::top(format)))
                    .then_some(Field { pattern, format })
            }
            Value::Natural(Operation::Div, pattern, divisor) => {
                let format = format_of(divisor)?;
                let sign = 1 << (format.bits() - 1);
                self.below(pattern)
                    .is_some_and(|most| most < sign)
                    .then_some(Field { pattern, format })
            }
            _ => None,
        }
    }

    /// Returns the values that a test of a pattern's exponent field narrows:
    /// the pattern, and the values it was computed from that have the same
    /// field.
    ///
    /// If the pattern comes from [`Self::kept`], that is the value it kept. If
    /// it comes from a match, it is the result of the only arm that can have
    /// been taken. An arm is ruled out if it returns a constant that fails the
    /// test or that the match is known not to return.
    fn chain(&self, narrowing: &Narrowing) -> Vec<usize> {
        let format = narrowing.format;
        let outside = |pattern: u128, choice: usize| {
            let Some(pattern) = u64::try_from(pattern)
                .ok()
                .filter(|&pattern| pattern <= format.greatest())
            else {
                return false;
            };
            let field = Magnitude::field_of(format, pattern);
            let known = self.magnitudes[choice].of(format);
            field < narrowing.least
                || field > narrowing.most
                || known.meet(Magnitude::of_pattern(format, pattern)) == Magnitude::NOTHING
        };
        let mut chain = vec![narrowing.pattern];
        let mut pattern = narrowing.pattern;
        loop {
            let next = match self.values[pattern] {
                Value::Choice(choice) => {
                    let mut returned = self.choices[choice].iter().copied().filter(|&arm| {
                        !self
                            .number(arm)
                            .is_some_and(|number| outside(number, pattern))
                    });
                    match (returned.next(), returned.next()) {
                        (Some(arm), None) if self.number(arm).is_none() => Some(arm),
                        _ => None,
                    }
                }
                _ => self.kept(pattern, format),
            };
            let Some(next) = next else {
                return chain;
            };
            chain.push(next);
            pattern = next;
        }
    }
}

struct Field {
    pattern: usize,
    format: Format,
}
