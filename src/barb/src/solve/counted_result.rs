//! Verify affine result counts over every return of a counted recursion.

use crate::Bounds;
use crate::domain::Bound;
use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{
    Arm, Block, Built, Call, CallExit, Evaluation, Field, Kind, Numeric, Term, Test, Var,
};

use super::steps::{Loop, PairBounds};
use super::walk::bounds_of;
use crate::FnId;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Length {
    terms: Vec<(Var, i32)>,
    constant: Bound,
}

impl Length {
    const fn constant(constant: Bound) -> Self {
        Self {
            terms: Vec::new(),
            constant,
        }
    }

    fn param(param: usize) -> Self {
        Self {
            terms: vec![(param, 1)],
            constant: 0,
        }
    }

    fn shift(&self, by: Bound) -> Option<Self> {
        Some(Self {
            constant: self.constant.checked_add(by)?,
            terms: self.terms.clone(),
        })
    }

    fn add(mut self, other: &Self) -> Option<Self> {
        for &(param, scale) in &other.terms {
            match self.terms.binary_search_by_key(&param, |&(param, _)| param) {
                Ok(at) => self.terms[at].1 = self.terms[at].1.checked_add(scale)?,
                Err(at) => self.terms.insert(at, (param, scale)),
            }
        }
        self.constant = self.constant.checked_add(other.constant)?;
        Some(self)
    }

    fn scale(&self, by: i32) -> Option<Self> {
        let terms = self
            .terms
            .iter()
            .map(|&(param, scale)| Some((param, scale.checked_mul(by)?)))
            .collect::<Option<_>>()?;
        Some(Self {
            terms,
            constant: self.constant.checked_mul(Bound::from(by))?,
        })
    }

    fn known(&self, equal: &[Option<Bound>]) -> Option<Self> {
        let mut found = self.constant;
        let mut terms = Vec::new();
        for &(param, scale) in &self.terms {
            if let Some(exact) = equal[param] {
                found = found.checked_add(exact.checked_mul(Bound::from(scale))?)?;
            } else {
                terms.push((param, scale));
            }
        }
        Some(Self {
            terms,
            constant: found,
        })
    }

    pub(super) fn bounds(&self, inputs: &[Bounds]) -> Bounds {
        if inputs.iter().any(|input| input.is_nothing()) {
            return Bounds::NOTHING;
        }
        let mut low = Some(self.constant);
        let mut high = low;
        for &(param, scale) in &self.terms {
            let bounds = inputs[param];
            let scale = Bound::from(scale);
            low = low.and_then(|low| low.checked_add(scale * Bound::from(bounds.low)));
            high = high
                .zip(bounds.high)
                .and_then(|(high, limit)| high.checked_add(scale * Bound::from(limit)));
        }
        bounds_of(low, high)
    }

    pub(super) fn induction_bounds(
        &self,
        stepping: Option<&Loop>,
        induction: &[Option<PairBounds>],
    ) -> Bounds {
        stepping
            .and_then(|stepping| {
                stepping
                    .pairs
                    .iter()
                    .zip(induction)
                    .find_map(|(pair, starting)| {
                        pair.result(&self.terms, self.constant, starting.as_ref()?)
                    })
            })
            .unwrap_or(Bounds::ANY)
    }

    pub(super) fn equal_argument(&self, known: impl Fn(Var) -> Option<Bound>) -> Option<Var> {
        let mut offset = self.constant;
        let mut argument = None;
        for &(param, scale) in &self.terms {
            if let Some(value) = known(param) {
                offset = offset.checked_add(value.checked_mul(Bound::from(scale))?)?;
            } else if scale == 1 && argument.is_none() {
                argument = Some(param);
            } else {
                return None;
            }
        }
        (offset == 0).then_some(argument).flatten()
    }

    pub(super) const fn related_to(&self) -> Option<(Var, Bound)> {
        let [(param, 1)] = self.terms.as_slice() else {
            return None;
        };
        Some((*param, self.constant))
    }
}

pub(super) fn summaries(
    numeric: &Numeric,
    groups: &[Vec<FnId>],
    recursive: &[bool],
    loops: &[Option<Loop>],
) -> Vec<Option<Length>> {
    let mut summaries = vec![None; numeric.functions.len()];
    for group in groups {
        let [id] = group.as_slice() else {
            continue;
        };
        let at = id.index();
        let function = &numeric.functions[at];
        let Evaluation::Body(body) = &function.evaluation else {
            continue;
        };
        let mut proof = Proof {
            summaries: &summaries,
            numeric,
            id: at,
            hypothesis: None,
            values: function
                .counts
                .iter()
                .enumerate()
                .map(|(at, &counts)| counts.then(|| Length::param(at)))
                .collect(),
            equal: vec![None; function.counts.len()],
        };
        let result = if !recursive[at] {
            proof.block(body, Proof::value)
        } else if proof.returns(body) {
            loops[at]
                .as_ref()
                .and_then(|stepping| proof.counted(body, stepping))
                .or_else(|| proof.preserves(body))
        } else {
            None
        };
        summaries[at] = result;
    }
    summaries
}

struct Proof<'a> {
    summaries: &'a [Option<Length>],
    numeric: &'a Numeric,
    id: usize,
    hypothesis: Option<Length>,
    values: Vec<Option<Length>>,
    equal: Vec<Option<Bound>>,
}

impl Proof<'_> {
    fn preserves(&mut self, body: &Block) -> Option<Length> {
        for param in 0..self.values.len() {
            if let Some(length) = self.values[param].clone() {
                self.hypothesis = Some(length);
                if self.block(body, Self::verifies) {
                    return self.hypothesis.take();
                }
            }
        }
        None
    }

    /// Whether a path returns without a call of the definition itself.
    /// Without one, every hypothesis would verify.
    fn returns(&self, block: &Block) -> bool {
        block
            .statements
            .iter()
            .map(|statement| &statement.term)
            .chain([&block.tail])
            .all(|term| match &term.kind {
                Kind::Call(call) => call.callee != self.id && !self.diverges(term),
                Kind::Match { arms, .. } => arms.iter().any(|arm| self.returns(&arm.body)),
                Kind::Copy(_) | Kind::Const { .. } | Kind::Build { .. } => true,
            })
    }

    fn diverges(&self, term: &Term) -> bool {
        let Kind::Call(call) = &term.kind else {
            return false;
        };
        call.exit == CallExit::Diverges
            || matches!(self.numeric.functions[call.callee].evaluation,
                    Evaluation::Known(bounds) if bounds.is_nothing())
    }

    fn counted(&mut self, body: &Block, stepping: &Loop) -> Option<Length> {
        for (count, built) in stepping.counted_returns() {
            if self.values[count].is_none()
                || built.is_some_and(|built| self.values[built].is_none())
            {
                continue;
            }
            let mut length = Length::param(count);
            if let Some(built) = built {
                length = length.add(&Length::param(built))?;
            }
            self.hypothesis = Some(length);
            if self.block(body, Self::verifies) {
                return self.hypothesis.take();
            }
        }
        None
    }

    fn block<T>(&mut self, block: &Block, finish: impl FnOnce(&mut Self, &Term) -> T) -> T {
        let level = self.values.len();
        for statement in &block.statements {
            let value = self.value(&statement.term);
            self.values.push(value);
        }
        let result = finish(self, &block.tail);
        self.values.truncate(level);
        result
    }

    fn verifies(&mut self, tail: &Term) -> bool {
        if let Kind::Match { on, arms, .. } = &tail.kind {
            return arms
                .iter()
                .all(|arm| self.arm(*on, arm, |proof, body| proof.block(body, Self::verifies)));
        }
        if self.diverges(tail) {
            return true;
        }
        let Some(expected) = self
            .hypothesis
            .as_ref()
            .and_then(|expected| expected.known(&self.equal))
        else {
            return false;
        };
        self.value(tail).and_then(|found| found.known(&self.equal)) == Some(expected)
    }

    fn value(&mut self, term: &Term) -> Option<Length> {
        match &term.kind {
            Kind::Copy(from) => self.values[*from].clone(),
            Kind::Const { value, exact, .. } if value.high == Some(value.low) => {
                Some(Length::constant(
                    exact.map_or(Some(Bound::from(value.low)), |x| Bound::try_from(x).ok())?,
                ))
            }
            Kind::Build { args, built, .. } => match *built {
                Built::Wrap => self.values[args[0]].clone(),
                Built::Step(rest) | Built::Push(rest) => self.values[args[rest]].as_ref()?.shift(1),
                Built::Empty => Some(Length::constant(0)),
                Built::Tag(_) => None,
            },
            Kind::Call(call) => self.call(call),
            Kind::Match { on, arms, .. } => {
                let mut common = None;
                for arm in arms {
                    if self.diverges(&arm.body.tail) {
                        continue;
                    }
                    let next = self.arm(*on, arm, |proof, body| proof.block(body, Self::value))?;
                    if common.as_ref().is_some_and(|known| *known != next) {
                        return None;
                    }
                    common = Some(next);
                }
                common
            }
            Kind::Const { .. } => None,
        }
    }

    fn arm<T>(&mut self, on: Var, arm: &Arm, visit: impl FnOnce(&mut Self, &Block) -> T) -> T {
        let level = self.values.len();
        let count = self.values[on].clone();
        let zero = match (&count, arm.test) {
            (Some(count), Test::Empty) => match count.terms.as_slice() {
                &[(param, 1)] => count.constant.checked_neg().map(|value| (param, value)),
                _ => None,
            },
            _ => None,
        };
        let prior = zero.map(|(param, value)| self.equal[param].replace(value));
        for binding in &arm.fields {
            let field = match (arm.test, binding.field) {
                (Test::Step(_), Field::Rest) => count.as_ref().and_then(|count| count.shift(-1)),
                (_, Field::Whole) => count.clone(),
                _ => None,
            };
            self.values.push(field);
        }
        let result = visit(self, &arm.body);
        if let Some((param, _)) = zero {
            self.equal[param] = prior.flatten();
        }
        self.values.truncate(level);
        result
    }

    fn call(&self, call: &Call) -> Option<Length> {
        let arg = |at: usize| self.values[*call.args.get(at)?].as_ref();
        match (
            call.recognition.arithmetic.map(|known| known.operation),
            call.recognition.sequence,
        ) {
            (Some(Operation::Add), _)
            | (None, Some(SequenceOperation::Prepend | SequenceOperation::ReverseOnto)) => {
                arg(0)?.clone().add(arg(1)?)
            }
            (None, Some(SequenceOperation::Length | SequenceOperation::Replace)) => arg(0).cloned(),
            (None, Some(SequenceOperation::Append)) => arg(0)?.shift(1),
            (None, None)
                if self.numeric.text_lengths
                    && matches!(
                        self.numeric.functions[call.callee].evaluation,
                        Evaluation::Capped(_)
                    ) =>
            {
                arg(0).cloned()
            }
            (None, None) => {
                let summary = if call.callee == self.id {
                    self.hypothesis.as_ref()?
                } else {
                    self.summaries[call.callee].as_ref()?
                };
                let mut result = Length::constant(summary.constant);
                for &(param, scale) in &summary.terms {
                    result = result.add(&arg(param)?.scale(scale)?)?;
                }
                Some(result)
            }
            _ => None,
        }
    }
}
